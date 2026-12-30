"""Run all finite integer and rational checks in this directory."""
from kummer_packets import check as check_packets
from competition import check_supports, check_cost
from words import word_data
from hgroup import generate
from operator_error import check as check_error
from sign_cost import check as check_signs

if not __debug__:
    raise RuntimeError("Run without -O.")

if __name__ == "__main__":
    check_packets()
    check_supports()
    check_cost()
    word_data()
    generate()
    check_error()
    check_signs()
