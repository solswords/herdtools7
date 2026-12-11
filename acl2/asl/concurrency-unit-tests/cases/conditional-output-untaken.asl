func F() => integer
begin
    return 5;
end;

func main() => integer
begin
    let b = FALSE;
    let x = 3;
    let result = if b then -F() else x;
    return result;
end;
