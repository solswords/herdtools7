func main() => integer
begin
    let addr = '0000000000000000000000000000000000000000000000000000000000001000';
    var a: array[[2]] of bits(8);
    let i = UInt(read_memory{8}(addr));
    a[[i]] = read_memory{8}(addr);
    write_memory{8}(addr, a[[0]]);
    return 0;
end;
