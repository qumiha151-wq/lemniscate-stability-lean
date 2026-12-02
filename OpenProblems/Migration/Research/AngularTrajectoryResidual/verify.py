"""Sequential replay of the angular-trajectory checks and declared bounds."""
from pathlib import Path
import argparse,json,subprocess,sys
from restore import restore
ROOT=Path(__file__).resolve().parent
def run():
    p=argparse.ArgumentParser();p.add_argument('--recompute',action='store_true');p.add_argument('--arb',action='store_true')
    p.add_argument('--to',type=Path,default=ROOT/'replay');a=p.parse_args();d=restore(a.to)
    read=lambda n:json.loads((d/(n+'.json')).read_bytes())
    def execute(script,*args):
        subprocess.run([sys.executable,str(d/(script+'.py')),*map(str,args)],check=True)
    fft=read('fft_adapt');schur=read('schur_adapt');jump=read('jumps_adapt')
    if a.recompute:
        execute('fft_residual','cheb_adapt','recomputed_fft');fft=read('recomputed_fft')
        execute('certify_jumps','cheb_adapt','recomputed_jumps');jump=read('recomputed_jumps')
        execute('certify_schur','cheb_adapt','recomputed_schur','--start',0,'--stop',227);schur=read('recomputed_schur')
        for k,i,p in ((4,223,14),(8,226,16)):
            tag='recomputed_coc'+str(k);execute('low_cocycle','cheb_adapt',tag,'--modes',k,'--start',i,'--stop',227,'--degree',p)
            ref=read(tag);rr=ref['rows'][-1];lo,hi=rr['full_dynamic_norm_lower']/ref['scale'],rr['full_dynamic_norm_upper']/ref['scale']
            if k==4:assert 1.004802<lo<=hi<1.004805
            else:assert 1.023849<lo<=hi<1.023852
    assert fft['complete'] and len(fft['rows'])==227
    assert [v['i'] for v in fft['rows']]==list(range(227))
    v=fft['totals'];den=fft['scale']
    for k,top,power in [('Wiener',647868,10),('L2',494479,11),('Wiener_Hminus2',271813,13),('log_scale',440199,14)]:
        assert sum(rr['upper'][k] for rr in fft['rows'])==v[k] and v[k]*10**power<=top*den
    assert schur['complete'] and len(schur['rows'])==227
    assert max(r['high_from_high'] for r in schur['rows'])<=340265000000
    assert max(r['low_feedback'] for r in schur['rows'])<=94131000000
    assert jump['total']['W']*10**17<750503*jump['rounding_denominator']
    if a.arb:
        execute('certify_residual','cheb_adapt','recomputed_arb','--start',0,'--stop',227,'--bits',112)
        exact=read('recomputed_arb')
        assert exact['complete'] and len(exact['certified_rows'])==227
        for rr in exact['certified_rows']:
            for k,q in rr['upper'].items():assert q<=fft['rows'][rr['index']]['upper'][k]
    print('Full-path angular defect, graph bounds, initial error and reference hashes verified.')
if __name__=='__main__':run()

