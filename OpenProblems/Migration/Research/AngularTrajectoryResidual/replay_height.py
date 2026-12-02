"""Replay the integrated vertical height certificate from the original angular path pieces."""
from pathlib import Path
import argparse,shutil,subprocess,sys,json
from restore import restore
ROOT=Path(__file__).resolve().parent
def main():
    p=argparse.ArgumentParser();p.add_argument('--recompute',action='store_true');p.add_argument('--to',type=Path,default=ROOT/'replay');a=p.parse_args()
    d=restore(a.to)
    for f in ('certify_center.py','certify_reference_lift.py','center_path.json','exact_lift.json'):
        shutil.copyfile(ROOT/f,d/f)
    if a.recompute:
        subprocess.run([sys.executable,str(d/'certify_center.py'),'cheb_adapt','recomputed_center','--start','0','--stop','227'],check=True)
        rec='recomputed_center'
    else:rec='center_path'
    c=json.loads((d/(rec+'.json')).read_bytes())
    assert c['complete'] and c['start']==0 and c['stop']==227 and [r['i'] for r in c['rows']]==list(range(227))
    assert c['total']==sum(r['center'] for r in c['rows']) and c['total']*10**15<=7165970*c['scale']
    subprocess.run([sys.executable,str(d/'certify_reference_lift.py'),'cheb_adapt',rec,'fft_adapt','recomputed_height','--mesh','32768'],check=True)
    h=json.loads((d/'recomputed_height.json').read_bytes());s=h['output_scale']
    assert h['angular_path_terminal_min_lower']*10**12>=236848929233*s
    assert h['angular_path_terminal_min_upper']*10**12<=236849532531*s
    assert h['log_scale_error_upper']*10**15<=4401992*s
    assert h['center_error_upper']*10**15<=12026154*s
    print('The continuously lifted angular reference has final minimum above 0.236848929233.')
if __name__=='__main__':main()

