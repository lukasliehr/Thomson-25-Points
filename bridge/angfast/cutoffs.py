"""The four thresholds in units of 10^-5, in the native reference labeling.

A future proof may increase PROVED. BASE must stay fixed for backward
compatibility with the original packet format. Search and verification
always use the same explicit values embedded in the archive header.
"""
from bridge.weak.limits import OUTER as LIMITS
from lens.check import require

BASE={0:21870,1:21870,429:20045,6066:20104}
PROVED={i:LIMITS[i]for i in BASE}

def values(data=None):
    if data is None:data=BASE
    require(type(data)is dict and len(data)==len(BASE),'cutoff table')
    result={int(key):v for key,v in data.items()}
    require(set(result)==set(BASE) and all(type(v)is int and 0<v<=PROVED[k]for k,v in result.items()),'unproved cutoff')
    return result
