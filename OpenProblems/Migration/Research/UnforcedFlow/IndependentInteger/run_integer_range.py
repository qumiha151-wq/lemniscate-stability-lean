"""Resume a disjoint fixed-point interval range, releasing native FLINT workspaces after each pair."""
from argparse import ArgumentParser
from pathlib import Path
import ctypes
import json
import os
import subprocess
import sys
import time


def memory_available():
    if os.name != 'nt':
        return True
    class Memory(ctypes.Structure):
        _fields_ = [('size',ctypes.c_uint32),('load',ctypes.c_uint32)]+[
            (n,ctypes.c_uint64) for n in ('ram','ram_free','commit','commit_free','virtual','virtual_free','extended')]
    state=Memory();state.size=ctypes.sizeof(state)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(state)):
        return True
    return state.ram_free>=1100*2**20 and state.commit_free>=1400*2**20


def run(folder,start,stop):
    if not __debug__:raise ValueError('Python assertions must be enabled.')
    assert 0<=start<stop<=227
    stem=f'independent_integer_{start}_{stop}'
    target=folder/(stem+'.json')
    while True:
        if target.exists():
            report=json.loads(target.read_bytes())
            assert report['start']==start and report['bits']==168
            assert all(row['i']==k and len(row['sub'])==2 for k,row in enumerate(report['rows'],start))
            index=start+len(report['rows'])
        else:index=start
        assert index<=stop
        if index==stop:break
        cmd=[sys.executable,'integer_source.py','correct_early',stem,'--start',str(start),'--stop',str(index+1)]
        for attempt in range(5):
            for _ in range(5):
                if memory_available():break
                time.sleep(3)
            process=subprocess.run(cmd,cwd=folder,capture_output=True)
            output=process.stdout+process.stderr
            sys.stdout.buffer.write(output);sys.stdout.buffer.flush()
            if process.returncode==0:break
            if attempt<4 and (b'allocate memory' in output.lower() or b'memoryerror' in output.lower()):
                print('Retrying pair',index,'in a fresh FLINT process.',flush=True)
                time.sleep(5*(attempt+1))
                continue
            raise SystemExit(process.returncode)
        updated=json.loads(target.read_bytes())['rows']
        assert len(updated)==index+1-start and updated[-1]['i']==index
    print('Completed pairs',start,'through',stop-1,flush=True)


if __name__=='__main__':
    p=ArgumentParser();p.add_argument('--data',type=Path,required=True)
    p.add_argument('--start',type=int,required=True);p.add_argument('--stop',type=int,required=True)
    a=p.parse_args();run(a.data.resolve(),a.start,a.stop)
