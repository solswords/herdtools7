func f(x: integer) => integer
begin
    let y = x;
    return 3;
end;

func main() => integer
begin
    let addr = '0000000000000000000000000000000000000000000000000000000000001000';
    let x = UInt(read_memory{8}(addr));
    let a = f(x);
    write_memory{8}(addr, a[0+:8]);
    return 0;
end;
