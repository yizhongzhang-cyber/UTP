"""State/validation functions for UTP Verify benchmark suite."""

def is_valid_age(age: int) -> bool:
    """Return True iff age is in [0, 150]."""
    return 0 <= age <= 150

def percentage(part: int, total: int) -> int:
    """Return part/total as an integer percentage (0-100)."""
    return (part * 100) // total

def next_id(current: int) -> int:
    """Increment an ID counter."""
    return current + 1

def bounded_increment(val: int, max_val: int) -> int:
    """Increment val but cap at max_val."""
    return val + 1 if val < max_val else max_val

def fee_calculation(amount: int, fee_bps: int) -> int:
    """Calculate fee: amount * fee_bps / 10000 (basis points)."""
    return amount * fee_bps // 10000
