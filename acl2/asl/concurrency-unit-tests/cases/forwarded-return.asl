func leaf() => integer
begin
    return 7;
end;

func middle() => integer
begin
    return leaf();
end;

func main() => integer
begin
    let result = middle();
    return result;
end;
