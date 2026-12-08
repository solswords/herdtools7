func main() => integer
begin
    let word = '1101';
    let start = 2;
    let empty = word[start+:0];
    return if empty == '' then 1 else 0;
end;
