func main() => integer
begin
    let x = 4;
    let matched = x IN {4};
    return if matched then 1 else 0;
end;
