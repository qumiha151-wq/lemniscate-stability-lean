"""Verify the additional terms of the positive-penalty restarted comparison by exact rational arithmetic."""
from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
import base64
import json
import lzma
from pathlib import Path


NAMES=('correct_early_geometry','curvature_caps','jacobi_smoothing','correct_early_unforced_tube','correct_early_endpoint')


def read_table(path):
    packed=json.loads(path.read_bytes())
    if 'parts' not in packed:
        return packed
    compressed=[]
    for part in packed['parts']:
        b=(path.parent/part['name']).read_bytes()
        assert sha256(b).hexdigest()==part['sha256']
        compressed.append(base64.b64decode(b,validate=True))
    raw=lzma.decompress(b''.join(compressed))
    assert len(raw)==packed['bytes'] and sha256(raw).hexdigest()==packed['sha256']
    return json.loads(raw)


def read_inputs(folder):
    tables={};hashes={}
    for name in NAMES:
        raw=(folder/(name+'.json')).read_bytes()
        hashes[name]=sha256(raw).hexdigest();tables[name]=json.loads(raw)
    src,caps,kernel,tube,endpoint=[tables[n] for n in NAMES]
    assert tube['all_454_pass'] and endpoint['all_454_pass']
    curve=caps['rows'];ref=src['rows'];ker=kernel['rows'];flow=tube['rows']
    assert len(curve)==len(ref)==len(ker)==len(flow)==454
    rows=[]
    for a,b,c,d in zip(ref,curve,ker,flow):
        assert (a['i'],a['j'])==(b['i'],b['j'])==(c['i'],c['j'])==(d['i'],d['j']) and d['passed']
        rows.append([a['i'],a['j'],a['h'],a['g'],a['rho_low'],a['rho_high'],a['weighted_source_integral'],a['weighted_source_sup'],
                     b['root'],b['V'],b['W'],b['U'],b['N'],c['past'],c['V'],c['W'],c['J'],c['U'],c['N'],
                     *c['scaled_coefficients'],*d['ratios']])
    columns=['pair','half','width_upper','closure','rho_low','rho_high','integrated_force','uniform_force',
             'root','slab_v','slab_w','slab_U','slab_N','first_precursor','window_V','window_W','window_J',
             'window_U','window_N','window_P','window_B','window_Q','curvature_ratio','gradient_ratio','length_ratio']
    return dict(source_sha256=hashes,columns=columns,rows=rows,endpoint=endpoint)


def verify(inputs, bits):
    mu=F(1,2**bits)
    gmax=F(1,10**9);log_tol=F(1,1000)
    assert (1+gmax)/(1-log_tol) < F(1002,1000)
    speed=1/((1-gmax)**4*(1-4*log_tol))
    assert speed < F(10041,10000)
    maximum_source=maximum_growth=F(0);maximum_ratios=[F(0)]*3
    previous=[]
    assert len(inputs['rows'])==454
    for rowno,row in enumerate(inputs['rows']):
        (i,j,h,g,lo,hi,load,sup,r,v,w,u,n,past,V,W,J,U,N,P,B,Q,*ratios)=map(F,row)
        assert (i,j)==(rowno//2,rowno%2) and 0<=g<gmax and 1 < lo*(1-gmax)
        assert min(r,v,w,u,n,h,load,sup)>0 and len(ratios)==3
        # Physical launch uses ds/(2*pi); the corrected closed reference
        # has radius >= lo*(1-gmax)>1. Its arclength curvature is <= r*v/radius.
        extra_sup=mu*hi**4*r*v
        extra=max(extra_sup/sup,h*extra_sup/load)
        assert extra<1
        maximum_source=max(maximum_source,extra)
        trial_rho=F(1002,1000)*hi
        relative_energy=mu*trial_rho**2*v*v/(2*r*r)
        assert speed*(1+relative_energy)<F(1005,1000)
        maximum_growth=max(maximum_growth,relative_energy)
        # Each lower-order field is first expressed in the physical
        # dimensionless derivatives on its own slab. The target window may
        # visit earlier slabs carrying a different Riccati scale.
        du=4*mu*trial_rho**2*(r*v)**2
        dn=mu*trial_rho**2*r*r*w+(r*v)*du
        previous.append((r**3*u+du,r**4*n+dn,trial_rho))
        assert past.denominator==1 and 0<=past<=rowno
        history=previous[int(past):]
        assert max(a for a,b,z in history) < U*r**3
        assert max(b for a,b,z in history) < N*r**4
        radius=max(z for a,b,z in history)
        change=mu*radius**2/r**2
        assert 5*V**2/2+change < P
        assert U+5*V*W < B
        assert 3*W**2+4*V*J+3*V**4/2+change*V**2 < Q
        for k,ratio in enumerate(ratios):
            assert 2*ratio<1
            maximum_ratios[k]=max(maximum_ratios[k],2*ratio)
    out=inputs['endpoint'];den=out['denominator']
    early=F(out['first_height_upper'],den);refend=F(out['last_reference_height_lower'],den)
    position=2*F(out['true_endpoint_position_error_upper'],den)
    terminal=refend-position;gap=terminal-early
    assert early<F(9,40)<terminal
    def upward(x):return -((-x.numerator*den)//x.denominator)
    def downward(x):return x.numerator*den//x.denominator
    return dict(denominator=den,penalty_power_of_two=-bits,subintervals=len(previous),first_height_upper=upward(early),
                reference_terminal_height_lower=downward(refend),true_position_error_upper=upward(position),
                true_terminal_height_lower=downward(terminal),true_separation_lower=downward(gap),
                upper_source_charge_fraction=upward(maximum_source),upper_added_native_growth_fraction=upward(maximum_growth),
                doubled_tube_ratios_upper=[upward(x) for x in maximum_ratios],physical_time=out['physical_time'],
                source_sha256=inputs['source_sha256'])


if __name__=='__main__':
    p=ArgumentParser();p.add_argument('--frozen',type=Path);p.add_argument('--table',type=Path)
    p.add_argument('--save-table',type=Path);p.add_argument('--output',type=Path);p.add_argument('--bits',type=int,default=66)
    a=p.parse_args();assert __debug__ and a.bits>0 and (a.frozen is None)!=(a.table is None)
    info=read_inputs(a.frozen) if a.frozen is not None else read_table(a.table)
    if a.save_table:a.save_table.write_bytes((json.dumps(info,separators=(',',':'))+'\n').encode())
    ans=verify(info,a.bits)
    if a.output:a.output.write_bytes((json.dumps(ans,indent=2)+'\n').encode())
    print(json.dumps(ans))
