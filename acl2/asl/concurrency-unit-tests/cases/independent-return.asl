func helper() => integer
begin
    let unrelated = 11;
    return 7;
end;

func main() => integer
begin
    let result = helper();
    return result;
end;
