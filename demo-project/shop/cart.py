"""Demo shop module: cart operations.

Written as a stand-in for AI-generated (vibe-coded) business logic so the
project scanner can be exercised on a nested, multi-file Python tree.
Seeded bug: remove_item clamps the new quantity at 0 but keeps the entry,
so cart entries never disappear and total_price counts stale rows.
"""

from typing import Dict


def add_item(cart: Dict[str, int], item: str, qty: int) -> Dict[str, int]:
    """Add qty of item to the cart; quantities never go negative."""
    if qty <= 0:
        return cart
    cart[item] = cart.get(item, 0) + qty
    return cart


def remove_item(cart: Dict[str, int], item: str, qty: int) -> Dict[str, int]:
    """Remove qty of item from the cart; the entry disappears when it reaches zero."""
    if qty <= 0:
        return cart
    if item in cart:
        cart[item] = cart.get(item, 0) - qty   # BUG: entry kept when qty reaches 0
    return cart


def total_price(cart: Dict[str, int], prices: Dict[str, int]) -> int:
    """Sum price*qty over every entry present in the cart."""
    total = 0
    for item, qty in cart.items():
        total = total + prices[item] * qty
    return total
