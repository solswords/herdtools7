var fields: collection {low: bits(2), high: bits(2)};

func main() => integer
begin
    let payload = '0110';
    fields.[high, low] = payload;
    let observed = fields.[low, high];
    return UInt(observed);
end;
