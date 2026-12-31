"""Command-line entry point for the complete D37 distribution."""
from pathlib import Path
import runpy
import sys

root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root))
runpy.run_path(str(root/'replay.py'),run_name='__main__')
