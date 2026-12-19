public class Banking
{
    public static (int newFrom, int newTo) Transfer(int fromBalance, int toBalance, int amount)
    {
        var newFrom = fromBalance - amount;
        var newTo   = toBalance   + amount;
        return (newFrom, newTo);
    }

    public static int ApplyDiscount(int price, int discountPct)
    {
        int result = price * (100 - discountPct) / 100;
        return result < 0 ? 0 : result;
    }
}
