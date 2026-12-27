#pragma once
// The global arrays use only nonnegative atom amplitudes. Shape is fitted between passes.
#ifndef ANG_COUNT
#define ANG_COUNT 48
#endif
constexpr int ANG_PAD = (ANG_COUNT + 15) / 16 * 16;
static inline double angSetting(const char* s, double fallback){
    const char* t = getenv(s);
    return t ? atof(t) : fallback;
}
struct AngAtom {
    int target;
    double lambda[N+E+E], offset[F], weight;
};
struct AngFrame {
    int size = 0;
    double knot[E];
    AngAtom atom[ANG_COUNT];
};
#ifdef ANG_TRAIN
constexpr int ANG_EXTRA = 9;
#else
constexpr int ANG_EXTRA = 0;
#endif
constexpr int ANG_PARAMS = ANG_COUNT * (1 + ANG_EXTRA);
