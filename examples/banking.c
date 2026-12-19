#include <stdint.h>

/* Transfer amount between accounts. Returns new from_balance. */
int transfer(int from_balance, int to_balance, int amount) {
    return from_balance - amount;
}

/* Apply percentage discount to price. */
int apply_discount(int price, int discount_pct) {
    int result = price * (100 - discount_pct) / 100;
    return result < 0 ? 0 : result;
}
