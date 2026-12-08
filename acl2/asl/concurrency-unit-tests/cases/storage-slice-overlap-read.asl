func main() => integer
begin
    let word = '1000';
    let pos = 3;
    let repeated = word[pos, pos];
    return if repeated == '11' then 1 else 0;
end;
