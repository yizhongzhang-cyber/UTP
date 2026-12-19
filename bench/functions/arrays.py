"""Array/numeric utility functions for UTP Verify benchmark suite."""

def bounded_sum(n: int, bound: int) -> int:
    """Sum integers 0..n-1, capped at bound."""
    return min(n * (n - 1) // 2, bound)

def clamp(val: int, lo: int, hi: int) -> int:
    """Clamp val to [lo, hi]."""
    return max(lo, min(hi, val))

def safe_divide(a: int, b: int) -> int:
    """Integer division, returns 0 if b==0."""
    return a // b if b != 0 else 0

def abs_val(x: int) -> int:
    """Absolute value."""
    return x if x >= 0 else -x

def max_of_two(a: int, b: int) -> int:
    """Return the larger of a and b."""
    return a if a >= b else b
