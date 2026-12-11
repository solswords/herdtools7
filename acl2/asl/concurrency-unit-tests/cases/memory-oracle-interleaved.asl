func main() => integer
begin
    let addr = '0000000000000000000000000000000000000000000000000000000000000000';
    let first = read_memory{8}(addr);
    let choice = ARBITRARY: integer{0..1};
    if choice == 1 then
        write_memory{8}(addr, first);
    else
        let skipped = read_memory{8}(addr);
    end;
    let second = read_memory{16}(addr);
    let last = ARBITRARY: integer{0..1};
    return last;
end;
