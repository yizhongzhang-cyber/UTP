"""Finance functions for UTP Verify benchmark suite."""

def transfer(from_bal: int, to_bal: int, amount: int) -> tuple:
    """Transfer amount from from_bal to to_bal."""
    return from_bal - amount, to_bal + amount

def deposit(balance: int, amount: int) -> int:
    """Deposit amount into balance."""
    return balance + amount

def withdraw(balance: int, amount: int) -> int:
    """Withdraw amount from balance."""
    return balance - amount

def compound_interest(principal: int, rate_pct: int, periods: int) -> int:
    """Simple interest: principal * (1 + rate_pct/100 * periods)."""
    return principal + principal * rate_pct * periods // 100

def split_payment(total: int, parts: int) -> int:
    """Split total into equal parts, return one part."""
    return total // parts
