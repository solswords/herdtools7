func split{N}(a: bits(N), n: integer) => (integer, bits(N))
begin
    return (n, a);
end;

func main() => integer
begin
    let word = '001';
    let count = 1;
    var i: integer;
    var bits_out: bits(3);
    (i, bits_out) = split{3}(word, count);
    let copy = bits_out;
    return i;
end;
