var bank: collection {lo: bits(2), mid: bits(1), hi: bits(3)};

func main() => integer
begin
    let data_value = '10111';
    bank.[hi, lo] = data_value;
    let keep = bank.mid;
    bank.mid = '1';
    assert bank.[lo, hi] == '11101';
    return if keep == '0' then 1 else 0;
end;
