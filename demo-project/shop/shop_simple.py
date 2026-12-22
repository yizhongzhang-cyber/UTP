"""Demo shop — simplified for Z3 refinement checking.

Uses int (0/1) flags instead of bool/dict so py_translate can
deterministically generate impl Designs without Dict/Bool barriers.

Seeded bugs:
  1. apply_coupon: guard checks used==1 but caller can pass used=0 twice → coupon reusable
  2. remove_item: entry kept when qty drops to zero → stale entries in cart
"""

def add_item(cart_qty: int, qty: int) -> int:
    """Add qty to existing cart quantity; always non-negative."""
    result = cart_qty + qty
    if result < 0:
        result = 0
    return result


def remove_item(cart_qty: int, qty: int) -> int:
    """Remove qty; result clamped to 0. BUG: should signal deletion when == 0."""
    result = cart_qty - qty
    if result < 0:
        result = 0
    return result


def apply_discount(amount: int, percent: int) -> int:
    """Apply percent (0-50) to amount; result >= amount//2."""
    if percent > 50:
        percent = 50
    result = amount - amount * percent // 100
    if result < 0:
        result = 0
    return result


def apply_coupon(amount: int, used: int, value: int) -> int:
    """Subtract value once (used==0 path); never below zero.
    BUG: used flag is not updated, caller can pass used=0 twice."""
    if used == 1:
        return amount
    result = amount - value
    if result < 0:
        result = 0
    return result


def process_payment(balance: int, amount: int) -> int:
    """Deduct amount from balance only when sufficient; never below zero."""
    if amount > balance:
        return balance
    return balance - amount


def create_order(stock: int) -> int:
    """Order quantity is min(stock, 3)."""
    if stock > 3:
        return 3
    return stock


def cancel_order(status: int) -> int:
    """Cancel (status 1→2) only from created state (status==1); paid(2) stays paid."""
    if status == 1:
        return 2
    return status
