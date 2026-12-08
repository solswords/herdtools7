func main() => integer
begin
    var first: integer = 2;
    var second: integer = 7;
    let high = 4;
    let (selected, -) = (first, second) as (integer{0..high}, integer{0..high});
    return selected;
end;
