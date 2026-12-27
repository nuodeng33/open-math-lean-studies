"""Exercise the bridge tests on the published receipt."""
import subprocess
import sys
import replay as r

if __name__ == "__main__":
    info = r.verify()
    try:
        r.read_index(b"{}")
    except ValueError:
        pass
    else:
        raise ValueError("accepted substitute index")
    subprocess.run([sys.executable, "-B", str(r.SOURCE / "test_join.py"),
                    "--repo", str(r.ROOT), "--verify", str(r.HERE / "Bridge.b64"),
                    "--sha", info["sha256"]], check=True)
