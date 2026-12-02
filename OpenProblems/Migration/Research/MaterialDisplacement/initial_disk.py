"""Check the disk inside the initial convex hull using eight exact material labels."""
from fractions import Fraction
from pathlib import Path
import json,sys
try:
    from flint import acb,arb,ctx
except ImportError:
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'pydeps'))
    from flint import acb,arb,ctx

def disk(source):
    g=json.loads(source.read_bytes())
    ctx.prec=144
    labels=(136,183,3313,4280,4234,4136,40,38)
    coords=[]
    for a,b in g['coef']:
        coords.append([acb(arb(x)*g['scale']/g['den'],-arb(y)*g['scale']/g['den'])/acb(0,k)
                       for k,(x,y) in enumerate(zip(a,b),1)])
    points=[]
    for j in labels:
        s,c=(arb(2*j)/8192).sin_cos_pi()
        step=acb(c,s)
        powers=[step**k for k in range(1,g['modes']+1)]
        points.append(tuple(sum(a*z for a,z in zip(row,powers)).real for row in coords))
    target=arb(4136)/1000,-arb(50)/1000
    R=arb(28)/100
    for i,(ax,ay) in enumerate(points):
        n=(i+1)%len(points)
        bx,by=points[n]
        dx,dy=bx-ax,by-ay
        def left(point):
            return dx*(point[1]-ay)-dy*(point[0]-ax)
        assert all(left(q)>0 for j,q in enumerate(points) if j not in (i,n))
        signed=left(target)
        assert signed>0 and signed**2>R**2*(dx**2+dy**2)
    return dict(material_nodes=list(labels),material_denominator=8192,
                center=['517/125','-1/20'],initial_disk_radius='7/25')

