func constant_value() => integer
begin
    return 7;
end;

func main() => integer
begin
    let total = constant_value() + constant_value();
    return total;
end;
