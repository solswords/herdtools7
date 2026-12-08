func widths{N, M}(a: bits(N), b: bits(M)) => integer
begin
    let first = a;
    let second = b;
    return N - M;
end;

func main() => integer
begin
    let n = 2;
    let m = 3;
    let a: bits(n) = '01';
    let b: bits(m) = '101';
    return widths{n, m}(a, b);
end;
