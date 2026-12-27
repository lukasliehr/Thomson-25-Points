"""Read-only snapshot of a production queue, including dynamically created branches."""
from pathlib import Path
from collections import Counter
import argparse
import json

from production import enumerate_jobs


def snapshot(work):
    head=json.loads((work/'plan.json').read_bytes())
    depth=len(head['node'])
    by_origin=[Counter(),Counter()]
    pending_depth=Counter()
    for key,info in enumerate_jobs(work,head):
        if info is None:
            task=json.loads((work/'jobs'/(key+'.json')).read_bytes())
            group=by_origin[bool(task['count'])]
            group['pending']+=1
            pending_depth[len(key)-depth]+=1
            bits=key[depth:]
            mirrored=any(bits[j:j+2]=='01' for j in range(0,2*head.get('paired',0),2))
            group['open mass']+=(1+mirrored)*2.**(depth-len(key))
        else:
            group=by_origin[bool(info['before'])]
            group['done']+=1
            group['old leaves']+=info['before']
            group['checked leaves']+=info['leaves']
            group['children']+=len(info['children'])
            group['seconds']+=info['elapsed']
    print(head['node'],'initial proposals',head['before'],'initial open jobs',head['open'])
    for kind,group in zip(('fresh','source'),by_origin):
        print(kind,dict(group))
    print('pending jobs by depth from the selected root',dict(sorted(pending_depth.items())))
    print('remaining dyadic mass',sum(g['open mass']for g in by_origin))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path)
    snapshot(p.parse_args().work)
