func F(arg: integer) => integer
begin
    return arg;
end;

func main() => integer
begin
    let x = 3;
    let y = 5;
    return if F(x) == 3 then y else 0;
end;
