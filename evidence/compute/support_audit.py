"""Reconstruct direction-of-rounding and hull assumptions used by box cover."""
from fractions import Fraction as Q
import sys
from pathlib import Path
import json
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"source"/"checks"))
import Cap77Narrow as p
import Cap77NarrowIndependent as q
import Cap77NarrowTilt as t
import Cap77NarrowTiltIndependent as u

def inspect(lines, pts, upper, no_pad=False):
    for a,b in lines:
        assert a>=0
        if not no_pad and not upper: assert b<=0
        for x,y in pts:
            assert ((a*x+b>=y) if upper else (a*x+b<=y))
    return len(lines)*len(pts)
low_pts=[(Q(0),Q(0))]+[(Q(1,s),Q(p.W[s],10**6*s)) for s in range(2,41)]
ex_pts=[(Q(1,s),Q(p.W[s],10**6*s)) for s in range(3,41)]
cache_count=inspect(p.LOW,low_pts,False)+inspect(q.LOW,low_pts,False)
wide_count=sum(inspect(lines,ex_pts,upper,True)
              for lines,upper in [(t.LO,False),(t.HI,True),(u.LO,False),(u.HI,True)])
cnt=0
for n in range(1,41):
    for erase in (0,1):
        for s in range(3,41):
            assert p.log_up(s-erase) > 0 and q.rowlog(s-erase)>0
            x,y=Q(1,s),Q(p.W[s],10**6*s)
            z0=min(n,s-erase)*p.log_up(s-erase)
            z1=min(n,s-erase)*q.rowlog(s-erase)
            for a,b,c in t.supports(n,erase):
                assert a>=0 and b>=0 and a*x+b*y+c>=z0
                cnt+=1
            for a,b,c in u.intercepts(n,erase):
                assert a>=0 and b>=0 and a*x+b*y+c>=z1
                cnt+=1
print(json.dumps({"lower_hull_point_checks_with_virtual_width":cache_count,
    "exact_count_wide_hull_point_checks":wide_count,
    "full_range_affine_log_charge_point_checks":cnt},indent=2))
