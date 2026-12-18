func main() => integer
begin
    let addr = '0000000000000000000000000000000000000000000000000000000000001000';
    let probe = UInt(read_memory{8}(addr));
    let low = UInt(read_memory{8}(addr));
    let high = UInt(read_memory{8}(addr));
    let bounded = probe as integer{low..high};
    write_memory{8}(addr, bounded[0+:8]);
    return 0;
end;
