func pick{N}(a: bits(N), count: integer) => integer
begin
    return N - count;
end;

func main() => integer
begin
    let n = 3;
    let word = '001';
    return pick{n}(word, n);
end;
