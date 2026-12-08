func main() => integer
begin
    let value = -2;
    let sign = value[9:8];
    let low = value[1:0];
    return if (sign == '11') && (low == '10') then 1 else 0;
end;
