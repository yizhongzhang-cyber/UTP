pub fn transfer(from_balance: i64, to_balance: i64, amount: i64) -> (i64, i64) {
    let new_from = from_balance - amount;
    let new_to = to_balance + amount;
    (new_from, new_to)
}

pub fn apply_discount(price: i32, discount_pct: i32) -> i32 {
    let result = price * (100 - discount_pct) / 100;
    if result < 0 { 0 } else { result }
}
