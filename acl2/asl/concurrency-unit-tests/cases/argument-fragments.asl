func select_value(x: integer, unused: integer, literal: integer, again: integer) => integer
begin
    return x + literal + again;
end;

func main() => integer
begin
    let x = 7;
    let y = 7;
    let result = select_value(x + y, y, 3, x);
    return result;
end;
