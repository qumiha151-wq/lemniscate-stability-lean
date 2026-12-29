from pathlib import Path
import subprocess,sys
from concurrent.futures import ThreadPoolExecutor
def run(n):
    p=subprocess.run([prog,str(n)],stdout=subprocess.PIPE,text=True)
    print(p.stdout,end='',flush=True)
    return n,p.returncode,p.stdout
if __name__=='__main__':
    prog=str(Path(sys.argv[1]).resolve())
    jobs=int(sys.argv[2]) if len(sys.argv)>2 else 4
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        out=list(ex.map(run,[8,9,3,4,7,5,6,1,0]))
    if any(r for _,r,_ in out):
        raise SystemExit(1)
    if len(sys.argv)>3:
        Path(sys.argv[3]).write_text(''.join(t for _,_,t in sorted(out)), encoding='utf-8')
