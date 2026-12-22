"""Demo shop module: order lifecycle."""

STATES = ("created", "paid", "shipped", "cancelled")


def create_order(order_id: int, stock: int) -> dict:
    """Create an order record with quantity capped by available stock."""
    qty = stock if stock < 3 else 3
    return {"id": order_id, "qty": qty, "status": "created"}


def cancel_order(order: dict) -> dict:
    """Cancel an order that is still in the created state; paid orders stay paid."""
    if order["status"] == "created":
        order["status"] = "cancelled"
    return order
