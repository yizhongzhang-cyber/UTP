def transfer(from_balance: int, to_balance: int, amount: int) -> tuple:
    """Transfer amount between accounts."""
    # Bug: no check for negative balance
    new_from = from_balance - amount
    new_to = to_balance + amount
    return new_from, new_to
