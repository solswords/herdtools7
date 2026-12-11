func F() => integer
begin
    return 5;
end;

func main() => integer
begin
    let b = FALSE;
    let x = 3;
    let result = if b then x else -F();
    return result;
end;
