"""Use the involution of 59 on a box invariant under it."""
from functools import lru_cache
from lens.check import require,words


@lru_cache(maxsize=1)
def permutation():
    v=(24,20,18,16,23,22,21,11,19,9,17,7,15,14,13,12,3,10,2,8,1,6,5,4,0)
    require(len(v)==25 and all(v[v[i]]==i for i in range(25)))
    rows=words()[59].split(',')
    for i,link in enumerate(rows):
        image=''.join(chr(97+v[ord(c)-97]) for c in link)
        row=rows[v[i]]
        require(len(image)==len(row) and image in row*2,'incompatible links')
    edges=[(i,j)for i in range(25)for j in range(i+1,25)if chr(97+j)in rows[i]]
    require(len(edges)==69)
    a=tuple(edges.index(tuple(sorted((v[i],v[j]))))for i,j in edges)
    require(all(a[a[j]]==j for j in range(69)))
    return a


def three(key,b,e,t):
    """Split both e and its mate at t. The missing 10 case maps into 01."""
    from subtree import box
    require(key.partition('_')[0]=='59' and len(b)==138,'only on map 59')
    p=permutation()
    require(all(b[2*i:2*i+2]==b[2*j:2*j+2] for i,j in enumerate(p)),'asymmetric parent')
    require(type(e)is int and 0<=e<69 and p[e]!=e,'fixed edge')
    for u,v in ((0,0),(0,1),(1,1)):
        yield key+str(u)+str(v),box(box(b,e,t,u),p[e],t,v)
