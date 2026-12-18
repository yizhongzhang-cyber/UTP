"""Buggy version: AI forgot the balance check — typical vibe coding mistake."""


def transfer(from_balance: int, to_balance: int, amount: int):
    """Move `amount` from one account to another."""
    # BUG: no guard — from_balance can go negative
    new_from = from_balance - amount
    new_to = to_balance + amount
    return new_from, new_to
