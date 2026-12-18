public class Banking {
    public static long transfer(long fromBalance, long toBalance, long amount) {
        long newFrom = fromBalance - amount;
        long newTo   = toBalance  + amount;
        return newFrom;   // buggy: only returns one value
    }

    public static int applyDiscount(int price, int discountPct) {
        int result = price * (100 - discountPct) / 100;
        return result < 0 ? 0 : result;
    }
}
