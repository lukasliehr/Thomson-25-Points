#pragma once
#include "../../consistency/proof.h"
#include <immintrin.h>
#include <limits>
#include <bit>

// IEEE binary64 interval primitives with explicit per-operation rounding.
// The caller never needs to change the process rounding mode.
#if defined(__FAST_MATH__) || !defined(__AVX512F__)
#error "Use an AVX-512F machine, without fast math"
#endif
namespace speed {
using cert::check;
using cert::Z;
using cert::I;
static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits == 53);
// Spell the EVEX operations explicitly. In particular GCC may identify
// two different intrinsics whose constants round alike in nearest mode.
inline double add(double x, double y) {
    double r;
    asm("vaddsd %{ru-sae%}, %2, %1, %0" : "=v"(r) : "v"(x),"v"(y));
    return r;
}
inline double mul(double x, double y) {
    double r;
    asm("vmulsd %{ru-sae%}, %2, %1, %0" : "=v"(r) : "v"(x),"v"(y));
    return r;
}
inline double fma_u(double x, double y, double z) {
    asm("vfmadd213sd %{ru-sae%}, %2, %1, %0" : "+v"(x) : "v"(y),"v"(z));
    return x;
}
inline double quot(double x, double y) {
    double r;
    asm("vdivsd %{ru-sae%}, %2, %1, %0" : "=v"(r) : "v"(x),"v"(y));
    return r;
}
inline double down(double x, double y) { return -add(-x,-y); }
struct D {
    double l,h;
    D() = default;
    D(double x):l(x),h(x){}
    D(double a,double b):l(a),h(b){}
    double mag() const { return max(-l,h); }
    D inv() const { check(l>0); return {-quot(-1,h),quot(1,l)}; }
    D root() const {
        check(l>0);
        D r;
        asm("vsqrtsd %{rd-sae%}, %1, %1, %0" : "=v"(r.l) : "v"(l));
        asm("vsqrtsd %{ru-sae%}, %1, %1, %0" : "=v"(r.h) : "v"(h));
        return r;
    }
    friend D operator+(D x,D y) {return {down(x.l,y.l), add(x.h,y.h)};}
    friend D operator-(D x,D y) {return {down(x.l,-y.h), add(x.h,-y.l)};}
    friend D operator-(D x) {return {-x.h,-x.l};}
    friend D operator*(D x,D y) {
        if(x.l>=0) return { -mul(-y.l,y.l>=0?x.l:x.h),mul(y.h,y.h>=0?x.h:x.l) };
        if(x.h<=0) return -((-x)*y);
        return {-max(mul(-x.l,y.h),mul(-x.h,y.l)),max(mul(x.l,y.l),mul(x.h,y.h))};
    }
    friend D operator/(D x,D y) {return x*y.inv();}
    friend D sq(D x) {return {x.l<=0&&x.h>=0?0:-mul(-min(abs(x.l),abs(x.h)),min(abs(x.l),abs(x.h))),mul(x.mag(),x.mag())};}
};
inline double upper(D x,D y) {
    return x.l>=0 ? mul(y.h,y.h>=0?x.h:x.l) : x.h<=0 ? mul(y.l,y.l>=0?x.h:x.l)
                                                        : max(mul(x.l,y.l),mul(x.h,y.h));
}
inline D exact(I x) {
    check(x.mag()<(Z(1)<<53));
    return {x.a*0x1p-42,x.b*0x1p-42};
}
inline D ratio(int a, int b) { return {-quot(-double(a),b),quot(a,b)}; }
inline Z ceil42(double z) {
    check(std::isfinite(z)&&abs(z)<0x1p17);
    return static_cast<Z>(ceil(z*0x1p42));
}
inline void environment() {
    check((_mm_getcsr() & ((1u<<15)|(1u<<6)))==0); // no FTZ/DAZ
    check(add(1,0x1p-55)>1 && down(1,-0x1p-55)<1 && fma_u(1,1,0x1p-55)>1);
    check(mul(1+0x1p-52,1-0x1p-52)==1 && quot(1,3)>0x1.5555555555555p-2);
}
}
