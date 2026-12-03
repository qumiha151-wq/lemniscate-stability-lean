"""Restore the previously released trajectory and recheck a time window."""
from pathlib import Path
import argparse,json,shutil,subprocess,sys
from restore import restore
ROOT=Path(__file__).resolve().parent
def main():
    p=argparse.ArgumentParser();p.add_argument('--to',type=Path,default=ROOT/'replay');args=p.parse_args()
    dst=restore(args.to)
    for name in ('terminal_window.py','certify_reference_lift.py','certify_center.py','center_path.json','exact_lift.json'):
        shutil.copyfile(ROOT/name,dst/name)
    subprocess.run([sys.executable,str(dst/'terminal_window.py')],check=True)
    data=json.loads((dst/'terminal_windows.json').read_bytes());den=data['scale']
    expected=(3516847,6360215,9095583,11727016,13004896)
    assert len(data['interval_bounds'])==len(expected)
    for b,n in zip(data['interval_bounds'],expected):
        assert b['gap_over_initial_lower']*10**9>=n*den
    print('All five continuous time-window support gaps reproduce the stated lower bounds.')
if __name__=='__main__':main()
