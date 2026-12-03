"""Verify simultaneous curvature and length inequalities for the triangular family of restarted flows."""
from geometric_load import here,read,json,np,Q,arb,ctx,up
from math import pi,sqrt
import argparse

def small(x):
    return float(x)/1.00000001

def interval_widths():
    m=read('cheb_adapt');tag=read('radau_tight')
    h=[]
    for row in tag['rows']:
        i=row['i']
        for sub in row['sub']:
            h.append(Q(m['knots'][i+1]-m['knots'][i],m['time_scale'])*(Q(*sub['end'])-Q(*sub['begin'])))
    return h

def run(tag):
    ctx.prec=144
    src=read(tag+'_geometry');sm=read('jacobi_smoothing');caps=read('curvature_caps')
    tr=read('transport_complete');weak=read('reduced_tube');rc=read('riccati_certified')
    hs=interval_widths();ts=[Q(0)]
    for h in hs:ts.append(ts[-1]+h)
    ex=[Q(0)];rows=[];loads=[];sups=[]
    for i,sub in enumerate(src['rows']):
        srow=sm['rows'][i];c=caps['rows'][i];r=c['root']
        idx=sub['i'];assert (idx,sub['j'])==(srow['i'],srow['j'])==(c['i'],c['j'])
        root=Q(rc['rows'][idx]['root_num'],rc['rows'][idx]['root_den']);assert float(root)==r
        ex.append(ex[-1]+hs[i]*root**4*Q(1005,1000))
        loads.append(sub['weighted_source_integral']);sups.append(sub['weighted_source_sup'])
        assert sub['g']<1e-9 and sub['scalar_log_difference']<1e-6
        assert max(sub['normalized_curvature_difference'])<1e-5
        # Smoothing denominators include the allowed true log-length deviation.
        invrho=up(max((1.002/z['rho_low']) for z in src['rows'][srow['past']:i+1]))
        invrho=max(invrho,srow['rho_inverse_upper'])
        rho_term=up(sqrt(invrho))
        gain=[]
        for x in ex[:-1]:
            q=ex[-1]-x
            gain.append(up(float((arb(q.numerator)/q.denominator).exp().upper())))
        physical_L2=up(np.dot(gain,loads))
        L2=up(rho_term*physical_L2)
        d=small(srow['scaled_window']/r**4)
        # d is rounded downward. A smaller admissible smoothing window preserves
        # the reported constants and increases the far-source derivative bound.
        vals=[]
        for n in range(4):
            a=(2*n+1)/8
            extra=0.
            for k in range(i,-1,-1):
                gap=max(ts[i]-ts[k+1],Q(0))
                # For older source times d is the entire smoothing window.
                if small(float(gap))*.99>d*1.000001:break
                hh=up(float(hs[k]))
                integ=up(hh**(1-a)/(1-a))
                if gap>0:
                    integ=min(integ,up(hh*small(float(gap))**(-a)))
                extra+=up(gain[k]*sups[k]*integ)
            vals.append(up(srow['C'][n]*(L2*d**(-a)+rho_term*up(extra)/.99**a)))
        V,W=c['V'],c['W']
        old=weak['rows'][i]
        # Weak's first normalized L2 cap represents the physical base reference.
        vbar2=up((old['reference_L2'][0]+c['curvature_box'][0])*r)
        le=up(invrho*vbar2*L2)
        drift=up(4*pi*le)
        ecurv=sub['normalized_curvature_difference']
        vr,wr,jr=[up(x+y) for x,y in zip(c['reference'],ecurv)]
        usedv=up(ecurv[0]+V*le+invrho*(vals[2]+(V*r)**2*vals[0])/r+wr*r*drift)
        usedw=up(ecurv[1]+2*W*le+invrho*(vals[3]+3*V*W*r**3*vals[0]+(V*r)**2*vals[1])/r**2+jr*r*drift)
        ratios=[up(usedv/c['curvature_box'][0]),up(usedw/c['curvature_box'][1]),up(le/.001)]
        passed=max(ratios)<1
        rows.append(dict(i=idx,j=sub['j'],physical_L2_path_upper=physical_L2,normalized_L2_path_upper=L2,
                         derivative_path_upper=vals,log_length_difference_upper=le,phase_difference_upper=drift,
                         normalized_curvature_upper=usedv,normalized_gradient_upper=usedw,ratios=ratios,passed=passed))
        if not passed:break
    out=dict(input=tag,rows=rows,all_supplied_pass=all(s['passed'] for s in rows),all_454_pass=len(rows)==454 and all(s['passed'] for s in rows))
    (here/(tag+'_unforced_tube.json')).write_text(json.dumps(out,indent=2))
    print('intervals',len(rows),'all provided pass',out['all_supplied_pass'],'max ratios',np.max([z['ratios'] for z in rows],axis=0))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('tag');a=p.parse_args();run(a.tag)
