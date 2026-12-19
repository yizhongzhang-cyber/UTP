"""Example module: AI-generated banking logic, typical vibe coding output."""


def transfer(from_balance: int, to_balance: int, amount: int):
    """Move `amount` from one account to another. Neither balance goes negative."""
    new_from = from_balance - amount
    new_to = to_balance + amount
    return new_from, new_to


def apply_discount(price: int, discount_pct: int):
    """Apply a percentage discount. Result is never negative and never
    exceeds the original price."""
    result = price * (100 - discount_pct) // 100
    if result < 0:
        return 0
    return result
