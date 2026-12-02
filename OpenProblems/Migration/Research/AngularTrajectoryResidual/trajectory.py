"""Common paths and numeric imports for the standalone certificate. Nonlinear simulation is not needed to check the stored polynomials."""
from pathlib import Path
import os, argparse, json
os.environ["OPENBLAS_NUM_THREADS"]="1"
os.environ["OMP_NUM_THREADS"]="1"
import numpy as np
here=Path(__file__).resolve().parent
seedpath=here/"closure500.angle.json"
