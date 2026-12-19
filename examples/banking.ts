export function transfer(fromBalance: number, toBalance: number, amount: number): [number, number] {
  const newFrom = fromBalance - amount;
  const newTo = toBalance + amount;
  return [newFrom, newTo];
}

export function applyDiscount(price: number, discountPct: number): number {
  const result = Math.floor(price * (100 - discountPct) / 100);
  return result < 0 ? 0 : result;
}
