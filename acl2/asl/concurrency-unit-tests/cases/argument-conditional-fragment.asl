func first(x: integer, y: integer) => integer
begin
    return x;
end;

func main() => integer
begin
    let guard_value = 1;
    let right = 3;
    return first(if guard_value == 1 then 4 else 5, right);
end;
