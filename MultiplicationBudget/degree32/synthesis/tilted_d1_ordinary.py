"""Check all ordinary finite places relevant to parity on the tilted horizontal curve."""
from d1_ordinary_exhaustion import main as ordinary_supports
from d1_finite_poles import run as finite_t_poles
from d1_ray_poles import main as ray_poles
from d1_collision_poles import main as collision_poles


def verify():
    ordinary_supports(slope=1)
    finite_t_poles(slope=1)
    ray_poles(slope=1)
    collision_poles(slope=1)


if __name__=="__main__":
    verify()
