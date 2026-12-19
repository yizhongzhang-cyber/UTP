package banking

// Transfer moves amount from one account to another.
func Transfer(fromBalance int, toBalance int, amount int) (int, int) {
	newFrom := fromBalance - amount
	newTo := toBalance + amount
	return newFrom, newTo
}

// ApplyDiscount applies a percentage discount to a price.
func ApplyDiscount(price int, discountPct int) int {
	result := price * (100 - discountPct) / 100
	if result < 0 {
		return 0
	}
	return result
}
