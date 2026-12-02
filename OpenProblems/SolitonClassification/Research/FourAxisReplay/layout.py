from pathlib import Path
import os
import sys
source=Path(__file__).resolve().parent
here=Path(os.environ['FOUR_AXIS_OUTPUT']).resolve()
profiles=source.parent/'TwoInflectionProfiles'
sys.path.insert(0,str(source.parent/'ReflectedFirst'))
import mesh_replay as m
