export function transfer(fromBalance: number, toBalance: number, amount: number): [number, number] {
  const newFrom = fromBalance - amount;
  const newTo = toBalance + amount;
  return [newFrom, newTo];
}

export function transferBuggy(fromBalance: number, toBalance: number, amount: number): [number, number] {
  const newFrom = fromBalance - amount;
  const newTo = toBalance - amount;  // bug: should be +
  return [newFrom, newTo];
}

export function applyDiscount(price: number, discountPct: number): number {
  const result = Math.floor(price * (100 - discountPct) / 100);
  return result < 0 ? 0 : result;
}

export function clampedDiscount(price: number, discount: number): number {
  const d = Math.min(discount, price);
  return price - d;
}

export function classify(x: number): number {
  if (x < 0) {
    return -1;
  } else if (x === 0) {
    return 0;
  } else {
    return 1;
  }
}

export function sumRange(n: number): number {
  let total = 0;
  for (let i = 0; i < n; i++) {
    total += i;
  }
  return total;
}

export function dotProduct(n: number, scale: number): number {
  let acc = 0;
  for (let i = 0; i < n; i++) {
    acc += i * scale;
  }
  return acc;
}

export function absVal(x: number): number {
  return x < 0 ? -x : x;
}
