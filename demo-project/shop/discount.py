"""Demo shop module: discount and coupon calculation.

Seeded bug: apply_coupon does not check whether the coupon has already been
used, so a coupon can be applied twice.
"""

DISCOUNT_CAP = 0.5


def apply_discount(amount: int, percent: int) -> int:
    """Apply percent (0..100) to amount; the discount never exceeds 50% and
    the result never goes below zero."""
    if percent < 0:
        percent = 0
    if percent > 100:
        percent = 100
    frac = percent / 100
    if frac > DISCOUNT_CAP:
        frac = DISCOUNT_CAP
    result = amount - int(amount * frac)
    if result < 0:
        result = 0
    return result


def apply_coupon(amount: int, used: bool, value: int) -> int:
    """Subtract the coupon value from amount exactly once; amount never goes
    below zero and the coupon must not be reusable."""
    if used:
        return amount
    result = amount - value        # BUG: caller can pass used=false twice
    if result < 0:
        result = 0
    return result
