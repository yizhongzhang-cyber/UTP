"""Demo file for auto-verify pipeline."""


def transfer(from_balance: int, to_balance: int, amount: int):
    """Move `amount` from one account to another. Neither balance goes negative."""
    new_from = from_balance - amount
    new_to = to_balance + amount
    return new_from, new_to


def transfer_buggy(from_balance: int, to_balance: int, amount: int):
    """Move `amount` from one account to another. Neither balance goes negative."""
    # Bug: subtracts from wrong account
    new_from = from_balance - amount
    new_to = to_balance - amount
    return new_from, new_to
