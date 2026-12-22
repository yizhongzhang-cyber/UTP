"""Demo shop module: payment processing and refunds."""


def process_payment(balance: int, amount: int) -> dict:
    """Charge amount against balance; succeeds only when balance covers it
    and the balance never goes negative."""
    if amount <= 0 or amount > balance:
        return {"ok": False, "balance": balance}
    return {"ok": True, "balance": balance - amount}


def refund(order: dict, paid: int, amount: int) -> int:
    """Refund at most the amount actually paid for a cancelled order."""
    if order["status"] != "cancelled":
        return paid
    if amount > paid:              # seeded candidate: guard exists, keep tidy
        amount = paid
    return paid - amount
