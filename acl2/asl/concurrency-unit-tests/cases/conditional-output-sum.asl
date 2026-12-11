func F() => integer
begin
    return 5;
end;

func main() => integer
begin
    let b = TRUE;
    let x = 3;
    let result = if b then x + F() else x;
    return result;
end;
